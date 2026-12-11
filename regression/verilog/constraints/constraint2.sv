class a;
  rand int b1, b2, b3;
  static rand int b4;
  extern constraint c0;
  constraint c1 { b1 inside {3, 10}; }
  constraint c2 { if(b1 == 0) b2 == 10; else if(b1 == 5) b2 == 3; else b2 == 15; }
  constraint c3 { unique {b1, b2}; }
  constraint c4 { soft b3 > 4; }
  constraint c5 { solve b1 before b2; }
  static constraint c6 { b4 == 5; }
  constraint c7 { if(b1 == 1) { b2 == 1; b3 == 2; } }
  constraint c8;
endclass

constraint a::c0 { b1 == 0; }

module main;
endmodule
