// the replication is only zero, and alone, for the parameter value of the
// instance (11.4.12.1, 23.10)
module sub #(parameter int W = 1) (output logic [3:0] y);
  assign y = {(4-W){1'b0}};
endmodule
module top (output logic [3:0] y);
  sub #(.W(4)) u (.y(y));
endmodule
