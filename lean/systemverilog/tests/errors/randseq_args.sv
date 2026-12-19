function int F();
  int x;
  randsequence(main)
    main : add(1, 2);
    void add(int y) : { x = y; };
  endsequence
  return x;
endfunction
