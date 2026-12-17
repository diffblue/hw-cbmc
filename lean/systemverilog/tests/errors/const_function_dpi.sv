// a DPI import is not a constant function (13.4.3)
module const_function_dpi;
  import "DPI-C" function int c_f(int x);
  logic [c_f(1):0] x;
endmodule
