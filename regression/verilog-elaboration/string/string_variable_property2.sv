module main(input clk);
  string s = "a";
  always @(posedge clk) s <= {s, "b"};
  p0: assert property (@(posedge clk) s != "b");
endmodule
