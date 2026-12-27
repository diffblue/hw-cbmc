class a;
  rand bit b1;
  randc int b2;
  constraint c1 { b1 -> b2 == 0; }
  constraint c2 { solve b1 before b2; }
endclass
