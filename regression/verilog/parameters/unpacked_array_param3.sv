module main;
  localparam int arr[3] = '{1,2,3};
  localparam M = arr[1] + 1;
  always assert property (M == 3);
endmodule
