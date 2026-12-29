module sub #(parameter string MODE = "slow")(input clk);
  localparam string NAME = {MODE, "-", {2{"x"}}};
  reg [2:0] q = 0;

  if(NAME == "fast-xx")
    always @(posedge clk) q <= q == 3 ? 0 : q + 1;
  else
    always @(posedge clk) q <= q + 1;

  p0: assert property (@(posedge clk) q <= 3);
  p1: assert property (@(posedge clk) MODE == "fast");
  p2: assert property (@(posedge clk) MODE[0] == "f" && MODE < "slow");
endmodule

module main(input clk);
  parameter string P = "fa";
  sub #(.MODE({P, "st"})) s(clk);
endmodule
