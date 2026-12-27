module m(input logic rst, input logic rst2);
  if (1) begin : g
    default disable iff (rst2);
  end
  default disable iff (rst);
  default disable iff (rst2);
endmodule
