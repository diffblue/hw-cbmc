module main;
  logic [7:0] m;
  int r;
  // the arguments that are written must be variables (1800-2017 21.3, 21.4)
  initial r = $sscanf("1", "%d", 5);
endmodule
