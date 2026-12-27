module main;
  for (genvar i=0; i<1; i++) begin : g
    p: assert final ($bits(i) == 32);
    p_signed: assert final (i - 1 < 0);
  end
endmodule
