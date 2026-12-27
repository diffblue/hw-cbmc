// File inclusion (IEEE 1800-2023 22.4) and `__FILE__ (22.13)
`timescale 1ns/1ps
`include "inc/defs.svh"
`define hdr(f) `"f.svh`"
module include_top;
  logic [`WIDTH-1:0] x;
`include `hdr(sub)
  initial $display("%s:%0d", `__FILE__, `__LINE__);
endmodule
