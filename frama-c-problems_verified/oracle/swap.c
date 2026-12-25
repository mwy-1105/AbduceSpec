 /*@
 ensures *a == \old(*b) && *b == \old(*a);
 assigns *a, *b;
 */
 void swap(int* a, int* b){
    int tmp = *a;
    *a = *b;
    *b = tmp;
}