// A combinational loop is reported (the netlist is still printed).
module err_loop(input logic a, output logic y);
  logic t;
  assign t = a & y;
  assign y = ~t;
endmodule
