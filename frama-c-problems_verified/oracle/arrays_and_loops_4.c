#include<limits.h>

/*@
ensures \result == x;
*/
int test(int x) {
    int a = x;
    int y = 0;

    /*@
    loop invariant a == x - y;
    loop assigns y;
    loop assigns a;
    loop variant a;
    */
    while(a != 0) {
        y = y + 1;
        a = a - 1;
    }
    return y;
}