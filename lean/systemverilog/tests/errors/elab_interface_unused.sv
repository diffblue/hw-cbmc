// an interface that is not instantiated is checked with its default
// parameter values
interface bus #(parameter int W = 8);
  logic [W-1:0] data;
  assign data = undeclared_name;
endinterface
module top;
endmodule
