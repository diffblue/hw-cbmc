module main;
  always_comb begin
    parameter [3:0] p = 4;
    localparam q = p + 1;
    assert(q == 5);
  end
  localparam p = 7;
  always assert property (p == 7);
endmodule
