/*======================================================================
 Maratis Tiny C Library
 version 1.0
------------------------------------------------------------------------
 Copyright (c) 2015 Anael Seghezzi <www.maratis3d.org>
 Copyright (c) 2015 Marti Maria Saguer

 This software is provided 'as-is', without any express or implied
 warranty. In no event will the authors be held liable for any damages
 arising from the use of this software.

 Permission is granted to anyone to use this software for any purpose,
 including commercial applications, and to alter it and redistribute it
 freely, subject to the following restrictions:

 1. The origin of this software must not be misrepresented; you must not
    claim that you wrote the original software. If you use this software
    in a product, an acknowledgment in the product documentation would
    be appreciated but is not required.

 2. Altered source versions must be plainly marked as such, and must not
    be misrepresented as being the original software.

 3. This notice may not be removed or altered from any source
    distribution.

========================================================================*/
/*
   Image manipulation :
   - transformation (re-frame, mirror, rotation)
   - conversions (float, half, ubyte, linear, greyscale...)
   - filtering (convolution, Gaussian blur, Harris)
   - scaling (pyramid, generic, bilinear)
   - morphology (flood-fill, dilate, erode, thinning)
   - edge and corner detection (Sobel, Harris)

   to create the implementation,
   #define M_IMAGE_IMPLEMENTATION
   in *one* C/CPP file that includes this file.

   optional:
   include after *m_math.h*
   
   //////////////////////////////////////////////////////
   Example: create a 256x256 float image with 1 component:
 
   struct m_image foo1 = M_IMAGE_IDENTITY();
   struct m_image foo2 = M_IMAGE_IDENTITY();   
   int x, y;
   
   m_image_create(&foo1, M_FLOAT, 256, 256, 1);
   memset(foo1.data, 0, foo1.size * sizeof(float)); // clear to zero
   
   y = 128; x = 128;
   ((float *)foo1.data)[y * foo1.width + x] = 1.0f; // set (x, y) pixel to one
   
   m_image_gaussian_blur(&foo2, &foo1, 3, 3); // apply Gaussian blur
   
   m_image_destroy(&foo2);
   m_image_destroy(&foo1);
*/


#include <stdint.h>
#include <string.h>
#include <assert.h>

#define M_IMAGE_VERSION 1

#define M_VOID   0
#define M_BOOL   1
#define M_BYTE   2
#define M_UBYTE  3
#define M_SHORT  4
#define M_USHORT 5
#define M_INT    6
#define M_UINT   7
#define M_HALF   8
#define M_FLOAT  9
#define M_DOUBLE 10

struct m_image
{
   void *data;
   int size;
   int width;
   int height;
   int comp;
   char type;
};


#define M_IMAGE_IDENTITY() {0, 0, 0, 0, 0, 0}

#define M_MIN(a, b) (((a) < (b)) ? (a) : (b))

#define M_MAX(a, b) (((a) > (b)) ? (a) : (b))

#define M_ABS(a) (((a) < 0) ? -(a) : (a))

#define M_CLAMP(x, low, high) (((x) > (high)) ? (high) : (((x) < (low)) ? (low) : (x)))


/*@
   requires \valid(dest + (0..2));
   requires \valid_read(src + (0..2));
   requires \separated(dest + (0..2), src + (0..2));

   ensures (M_MAX(M_MAX(src[0], src[1]), src[2]) - M_MIN(M_MIN(src[0], src[1]), src[2]) == 0 || M_MAX(M_MAX(src[0], src[1]), src[2]) == 0) ==> (dest[0] == 0);
   ensures (M_MAX(M_MAX(src[0], src[1]), src[2]) - M_MIN(M_MIN(src[0], src[1]), src[2]) == 0 || M_MAX(M_MAX(src[0], src[1]), src[2]) == 0) ==> (dest[1] == 0);
   ensures (M_MAX(M_MAX(src[0], src[1]), src[2]) - M_MIN(M_MIN(src[0], src[1]), src[2]) != 0 && M_MAX(M_MAX(src[0], src[1]), src[2]) != 0 && src[0] == M_MAX(M_MAX(src[0], src[1]), src[2])) ==> (dest[0] == (src[1]-src[2])/(M_MAX(M_MAX(src[0], src[1]), src[2])-M_MIN(M_MIN(src[0], src[1]), src[2]))*60);
   ensures (M_MAX(M_MAX(src[0], src[1]), src[2]) - M_MIN(M_MIN(src[0], src[1]), src[2]) != 0 && M_MAX(M_MAX(src[0], src[1]), src[2]) != 0 && src[0] != M_MAX(M_MAX(src[0], src[1]), src[2]) && src[1] == M_MAX(M_MAX(src[0], src[1]), src[2])) ==> (dest[0] == (2 + (src[2]-src[0])/(M_MAX(M_MAX(src[0], src[1]), src[2])-M_MIN(M_MIN(src[0], src[1]), src[2]))) * 60);
   ensures (M_MAX(M_MAX(src[0], src[1]), src[2]) - M_MIN(M_MIN(src[0], src[1]), src[2]) != 0 && M_MAX(M_MAX(src[0], src[1]), src[2]) != 0 && src[0] != M_MAX(M_MAX(src[0], src[1]), src[2]) && src[1] != M_MAX(M_MAX(src[0], src[1]), src[2])) ==> (dest[0] == (4 + (src[0]-src[1])/(M_MAX(M_MAX(src[0], src[1]), src[2])-M_MIN(M_MIN(src[0], src[1]), src[2]))) * 60);
   ensures (M_MAX(M_MAX(src[0], src[1]), src[2]) - M_MIN(M_MIN(src[0], src[1]), src[2]) != 0 && M_MAX(M_MAX(src[0], src[1]), src[2]) != 0) ==> (dest[1] == (M_MAX(M_MAX(src[0], src[1]), src[2])-M_MIN(M_MIN(src[0], src[1]), src[2])) / (M_MAX(M_MAX(src[0], src[1]), src[2])));
   ensures dest[2] == M_MAX(M_MAX(src[0], src[1]), src[2]);

   assigns dest[0..2];
*/
void m_RGB_to_HSV(float *dest, const float *src)
{
   float r = src[0];
   float g = src[1];
   float b = src[2];
   float h = 0;
   float s = 0;
   float v = 0;
   float min = r;
   float max = r;
   float delta;

   min = M_MIN(min, g);
   min = M_MIN(min, b);
   max = M_MAX(max, g);
   max = M_MAX(max, b);
   delta = max - min;
   v = max;

   if (delta == 0 || max == 0) {
      dest[0] = h; dest[1] = s; dest[2] = v;
      return;
   }

   s = delta / max;
   
   if (r == max)
      h = (g - b) / delta;
   else if (g == max)
      h = 2 + (b - r) / delta;
   else
      h = 4 + (r - g) / delta;
   
   h *= 60;
   // if (h < 0) h += 360;

   dest[0] = h; dest[1] = s; dest[2] = v;
}


/*@
   requires count > 0;
   requires \valid(dest + (0..(3*count-1)));
   requires \valid(src + (0..(3*count-1)));
   requires \separated(dest+(0..(3*count-1)), src+(0..2*count-1));

   ensures \forall int j; (0 <= j && j < count) ==> (dest[3*j+0] == src[2*j+0] * src[2*j+0]);
   ensures \forall int j; (0 <= j && j < count) ==> (dest[3*j+1] == src[2*j+1] * src[2*j+1]);
   // ensures \forall int j; (0 <= j && j < count) ==> (dest[3*j+2] == src[2*j+0] * src[2*j+1]);

   assigns dest[0..3*count-1];
*/
void m_sst(float *dest, float *src, int count)
{
   int i;
   /*@
      loop invariant 0 <= i && i <= count;
      loop invariant \forall int j; (0 <= j && j < i) ==> (dest[3*j+0] == src[2*j+0] * src[2*j+0]);
      loop invariant \forall int j; (0 <= j && j < i) ==> (dest[3*j+1] == src[2*j+1] * src[2*j+1]);
      // loop invariant \forall int j; (0 <= j && j < i) ==> (dest[3*j+2] == src[2*j+0] * src[2*j+1]);
      loop assigns dest[0..(3*count-1)], i;
      loop variant count - i;
   */
   for (i = 0; i < count; i++) {
      float dx = src[2*i + 0];
      float dy = src[2*i + 1];
      dest[3*i+0] = dx*dx;
      dest[3*i+1] = dy*dy;
      dest[3*i+2] = dx*dy;
      // src += 2;
      // dest += 3;
   }
}


/*@
   requires \valid(dest + (0..(count-1)));
   requires \valid(src + (0..(3*count-1)));
   requires \separated(dest+(0..(count-1)), src+(0..(3*count-1)));
   requires count > 0;


   ensures \forall int j; (0 <= j && j < count) ==> dest[j] == (src[3*j+0] * src[3*j+1] - src[3*j+2] * src[3*j+2]) / (src[3*j+0] + src[3*j+1] + 1e-8f);

   assigns dest[0..(count-1)];
*/
void m_harris_response(float *dest, float *src, int count)
{
   int i;
   /*@
      loop invariant 0 <= i && i <= count;
      loop invariant \forall int j; (0 <= j && j < i) ==> dest[j] == (src[3*j+0] * src[3*j+1] - src[3*j+2] * src[3*j+2]) / (src[3*j+0] + src[3*j+1] + 1e-8f);
      loop assigns dest[0..count-1], i;
      loop variant count - i;
   */
   for (i = 0; i < count; i++) {
      float dx2 = src[3*i+0];
      float dy2 = src[3*i+1];
      float dxy = src[3*i+2];
      dest[i] = (dx2 * dy2 - dxy * dxy) / (dx2 + dy2 + 1e-8f);
      // src += 3;
      // dest++;
   }
}


// void m_normalize_sum(float *dest, const float *src, int size)
// {
//    float sum = 0.0f; int i;
//    for(i = 0; i < size; i++)
//       sum += src[i];

//    if (sum > 0.0f) {
//       sum = 1.0f / sum;
//       for(i = 0; i < size; i++)
//          dest[i] = src[i] * sum;
//    }
//    else {
//       for(i = 0; i < size; i++)
//          dest[i] = src[i] * sum;
//    }
// }


// float m_mean(const float *src, int size)
// {
//    float mean = 0; int i;
//    for (i = 0; i < size; i++)
//       mean += (*src++);
//    return mean / size;
// }


// float m_squared_distance(const float *src1, const float *src2, int size)
// {
//    register float score = 0.0f; 
//    register int i;
//    register float x;

//    for (i = 0; i < size; i++) {
//       x = src2[i] - src1[i];
//       score += x * x;
//    }
//    return score;
// }


/*@
   ensures (type == M_BYTE || type == M_UBYTE) ==> (\result == sizeof(uint8_t));
   ensures (type == M_SHORT || type == M_USHORT || type == M_HALF) ==> (\result == sizeof(uint16_t));
   ensures (type == M_BOOL || type == M_INT || type == M_UINT) ==> (\result == sizeof(uint32_t));
   ensures type == M_FLOAT ==> \result == sizeof(float);
   ensures type == M_DOUBLE ==> \result == sizeof(double);
   ensures !(type == M_BYTE || type == M_UBYTE || type == M_SHORT || type == M_USHORT || type == M_HALF || M_BOOL || type == M_INT || type == M_UINT || type == M_FLOAT || type == M_DOUBLE) ==> \result == 0;
   assigns \nothing;
*/
int m_type_sizeof(char type)
{
   switch (type) {
   case M_BYTE:
   case M_UBYTE:
      return sizeof(uint8_t);
      break;
   case M_SHORT:
   case M_USHORT:
   case M_HALF:
      return sizeof(uint16_t);
      break;
   case M_BOOL:
   case M_INT:
   case M_UINT:
      return sizeof(uint32_t);
      break;
   case M_FLOAT:
      return sizeof(float);
      break;
   case M_DOUBLE:
      return sizeof(double);
      break;
   }
   return 0;
}