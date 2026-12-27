// The unsigned n-1 is 32'hFFFFFFFF (11.8.2), so the part-select has
// 2**32 bits, more than the implementation limit for constant values.
module const_width_limit;
  localparam [31:0] n = 0;
  localparam v = 5;
  localparam int k = v[n-1:0];
  wire [k:0] x;
endmodule
