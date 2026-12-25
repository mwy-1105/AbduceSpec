/*@
requires \valid(b);
requires \valid(a);
ensures h == \old(h);
ensures \result == (*a < *b) ? *b : *a;
assigns \nothing;
*/
int max_ptr(int *a, int *b){
    return (*a < *b) ? *b : *a ;
}
