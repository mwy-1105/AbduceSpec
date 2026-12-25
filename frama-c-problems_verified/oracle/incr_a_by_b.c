/*@
requires \separated(a, b);
ensures *a == \old(*a) + *b;
assigns *a;
*/
int incr_a_by_b(int* a, int const* b){
    *a += *b;
    return *a;
}
