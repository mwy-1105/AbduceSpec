#include <limits.h>

/*@
ensures \result == x || \result == y;
ensures \result >= x && \result >= y;
requires INT_MIN < y <= INT_MAX;
requires INT_MIN < x <= INT_MAX;
*/
int max ( int x, int y ) {
    if ( x >=y ) 
        return x ;
    return y ;
}
