module u_m(input clk);
  wire [3:0] x = 3;
endmodule

module leaf(input clk);
  // An upward reference into a generate block of the enclosing module
  // (1800-2017 23.8, 27.6).
  a: assert property (@(posedge clk) top.g.u.x == 3);
  b: assert property (@(posedge clk) top.g.y == 2);
endmodule

module top(input clk);
  if(1) begin : g
    wire [3:0] y = 2;
    u_m u(clk);
  end
  leaf l(clk);
endmodule
