module main;
  parameter MASK = 4'b0110;
  for (genvar i = 0; i < 4; i++) begin : g
    if (i > 0 && ((1 << (i - 1)) & MASK) != 0) begin : y
      p: assert final (i == 2 || i == 3);
    end
  end
endmodule
