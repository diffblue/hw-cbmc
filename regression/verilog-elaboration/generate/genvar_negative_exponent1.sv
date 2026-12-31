module main;
  for (genvar i = 0; i < 4; i++) begin : g
    if (i == 0 || 2 ** (i - 1) < 4) begin : y
      p: assert final (i < 3);
    end
  end
endmodule
