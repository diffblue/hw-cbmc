// each specialization has its own parameter values: $error in the
// specialization with W = 0
virtual class U #(parameter int W = 4);
  static function int w();
    if (W < 1) $error("W must be positive");
    return W;
  endfunction
endclass
module top;
  bit a [U#(2)::w()];
  bit b [U#(0)::w()];
endmodule
