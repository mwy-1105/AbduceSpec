
void arrayDouble(int *a, unsigned int n) {
    int p = 0;
  
    while (p < n) {
        a[p] = a[p] * 2;
        p = p + 1;
    } 
}