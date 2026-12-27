module main(input clk, input logic [3:0] x);
  property check_val(v);
    @(posedge clk) x == v;
  endproperty
  p0: assert property (check_val(4'd0));
  p1: assert property (check_val(x));
endmodule
