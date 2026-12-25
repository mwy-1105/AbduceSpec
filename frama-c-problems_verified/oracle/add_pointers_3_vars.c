#include <limits.h>

/*@
ensures \result == *a + *b + *r;
assigns \nothing;
*/
int add(int *a, int *b, int *r) {
    return *a + *b + *r;
}