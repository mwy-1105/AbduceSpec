/*@
  ensures \forall integer i; 0 <= i < n ==> \result >= a[i];
*/
int arraymax(int* a, int n) {
  int i = 1;
  int max = a[0];

  /*@
    loop invariant \forall integer k; 0 <= k < i ==> max >= a[k];
    loop assigns max;
    loop assigns i;
    loop variant n-i;
  */
  while (i < n) {
    if (max < a[i])
    max = a[i];
    i = i + 1;
  }
  return max;
}