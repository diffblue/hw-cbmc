`timescale 1ns/1ps
`timescale 10 us / 100 ns
`timescale 100ps/1fs
`unconnected_drive pull1
`nounconnected_drive
`pragma protect begin
`default_nettype none
`default_nettype wire
`default_nettype tri
`default_nettype tri0
`default_nettype tri1
`default_nettype wand
`default_nettype triand
`default_nettype wor
`default_nettype trior
`default_nettype trireg
`default_nettype uwire
`define NT wand
`default_nettype `NT
module m; endmodule
