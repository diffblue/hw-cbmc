module main;
  // 1800-2017 6.19.2: ranges of enum names
  enum {start = 10, step[3], stop[11:13] = 20, down[2:1]} e;
  p1: assert final (start == 10);
  p2: assert final (step0 == 11 && step1 == 12 && step2 == 13);
  p3: assert final (stop11 == 20 && stop12 == 21 && stop13 == 22);
  p4: assert final (down2 == 23 && down1 == 24);
endmodule
