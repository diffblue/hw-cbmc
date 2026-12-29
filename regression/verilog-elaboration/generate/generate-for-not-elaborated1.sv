module sub(input [1:0] x);
  for(genvar i = 0; i < 2; i++) begin : g
    wire d = x[i];
  end
endmodule

module main(input [1:0] x);

  // not the genvar of sub
  wire i = x[0];

  // sub is not part of the design
  if(0) sub s(x);

  p0: assert final (1);

endmodule
