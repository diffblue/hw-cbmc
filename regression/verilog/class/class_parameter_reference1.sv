class myClass #(parameter int P = 2, type T = byte);
  parameter int N = P + 1;
  // the parameters of the class are visible in the class
  localparam int M = N * 2;
  localparam int W = $bits(T);
endclass

module main;
endmodule
