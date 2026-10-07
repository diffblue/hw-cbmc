module main(
  input [127:0] rdata,
  input [7:0] w [0:15],
  output logic ok);

  // As nested_loop_flag1.sv, with 16 x 16 iterations. 'used' is only
  // read by selects with a constant index, which must not blow up RTL
  // construction either (https://github.com/diffblue/hw-cbmc/issues/2196).
  logic [15:0] used;
  logic found;

  always_comb begin
    used = '0;
    ok = 1'b1;
    for (int i = 0; i < 16; i++) begin
      found = 1'b0;
      for (int j = 0; j < 16; j++)
        if (!found && !used[j] && w[i] == rdata[j*8 +: 8]) begin
          used[j] = 1'b1;
          found = 1'b1;
        end
      ok = ok && found;
    end
  end

  // a match uses all bytes
  p0: assert final (ok -> used == 16'hffff);

endmodule
