module child(input wire a, output wire y);
  assign y = a;
endmodule
module top(input wire a, output wire y);
  child u(.a(a), .y(y));
endmodule
