package glb;
  localparam int arr[3] = '{1,2,3};
  localparam logic [7:0] v = 8'h12;
endpackage
module main;
  localparam M = glb::arr[1] + 1;
  localparam K = glb::v[4];
  always assert property (M == 3 && K == 1);
endmodule
