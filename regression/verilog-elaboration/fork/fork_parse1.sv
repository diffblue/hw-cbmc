module main;

  reg a, b;

  // 1800-2017 A.6.3 par_block
  initial fork : f1
    a = 1;
  join_none

  initial fork
    b = 1;
  join_any

endmodule
