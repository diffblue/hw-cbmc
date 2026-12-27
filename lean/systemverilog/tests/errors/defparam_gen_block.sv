// the target of a defparam is a parameter of an instance, not of a
// generate block
module m;
  if (1) begin : g
    localparam int W = 1;
  end
  defparam g.W = 2;
endmodule
