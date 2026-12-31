module main;

  // Constant functions that return a struct are not supported.
  typedef struct packed {bit [3:0] a, b;} S;

  function automatic S f();
    f = 8'h10;
  endfunction

  localparam P = f();

  p0: assert final (P == 8'h10);

endmodule
