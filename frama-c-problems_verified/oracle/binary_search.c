/*@
requires n >= 0;
requires \internal: \forall integer i; 0 <= i < n ==> \forall integer j; 0 <= j < n ==> \separated(a+i, a+j);
ensures (\result >= 0 && \result < n && a[\result] == x) || \result == -1;
ensures (\result == -1) ==> (\forall integer i; 0 <= i < n ==> a[i] != x);
assigns \nothing;
*/
int binarysearch(int* a, int x, int n) {

    int low = -1;
    int high = n;
    int p;

    /*@
    loop invariant high <= n;
    loop invariant -1 <= low;
    loop assigns p;
    loop assigns low;
    loop assigns high;
    loop assigns a[0..n-1];
    loop variant high - low;
    */
    while (low+1 < high) {
        p = (low + high) / 2;
        if (a[p] == x) 
            return p;
        else 
            if (a[p] < x)
            low = p;
            else high = p;
    }
    return -1;
}
