class C;
  rand int x;
endclass
module m;
  C c = new;
  int y, s;
  initial s = c.randomize() with (x) { x < y; z > 0; };
endmodule
