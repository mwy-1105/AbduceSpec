#include <limits.h>

/*@
ensures \result == *p + *q;
assigns \nothing;
*/
int add(int *p, int *q) {
    return *p + *q;
}