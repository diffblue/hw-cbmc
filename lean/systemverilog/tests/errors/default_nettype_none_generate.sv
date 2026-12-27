// `default_nettype none applies to the generate blocks of the module
// (6.10, 22.8)
`default_nettype wire
`default_nettype none
module m(input wire a);
  if (1) begin : g
    assign z = a;
  end
endmodule
