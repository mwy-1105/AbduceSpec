#include <limits.h>

/*@
requires INT_MIN < val <= INT_MAX;;
requires INT_MIN < val <= INT_MAX;
ensures \result >= 0;
ensures \result == val;
ensures \result == -val;
ensures \result == (val < 0 ? -val : val);
behavior positive:;
behavior negative:;
assumes val >= 0;
assumes val < 0;
assigns \nothing;
*/
int abs(int val) {
    if(val < 0) return -val;
    return val;
}