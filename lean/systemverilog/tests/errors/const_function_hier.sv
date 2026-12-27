// a constant function cannot contain hierarchical references (13.4.3)
module sub;
  localparam int P = 4;
endmodule
module const_function_hier;
  sub s ();
  function automatic int f();
    return s.P;
  endfunction
  localparam int W = f();
  logic [W-1:0] x;
endmodule
