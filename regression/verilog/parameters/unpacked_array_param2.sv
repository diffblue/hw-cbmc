module main;
  parameter  logic [3:0] PERMIT [3]   = '{4'b0001, 4'b0010, 4'b0100};
  localparam logic [7:0] Masks  [2:4] = '{8'hC, 8'h1E, 8'h39};
  parameter logic [31:0] p [3:0] = '{1, 2, 3, 4};

  always assert property (PERMIT[0] == 1 && PERMIT[2] == 4);
  always assert property (Masks[2] == 8'hC && Masks[4] == 8'h39);
  always assert property (p[3] == 1 && p[0] == 4);
endmodule
