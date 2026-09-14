module sub(input clk);
  if(1) begin : top
    localparam X = 5;
  end

  // The generate block `top' in this module shadows the name of the
  // top-level module. Its symbol does not exist yet when this localparam
  // is elaborated, so the reference is rejected rather than resolved to
  // the top-level module.
  localparam L = top.X;

  a: assert property (@(posedge clk) L == 5);
endmodule

module top(input clk);
  localparam X = 9;
  sub s(clk);
endmodule
