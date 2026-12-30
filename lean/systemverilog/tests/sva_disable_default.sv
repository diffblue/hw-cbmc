module sva_disable_default(input logic clk);
  property p(input logic enable = 1'b1);
    disable iff (!enable) 1'b1;
  endproperty

  ap: assert property (@(posedge clk) p());
endmodule
