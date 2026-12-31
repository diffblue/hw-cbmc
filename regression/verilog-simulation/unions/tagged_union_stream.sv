// 11.4.14.1: only an untagged union can be streamed
module top;
  typedef union tagged { int I; shortint S; } u_t;
  u_t w;
  bit [63:0] b;
  initial begin
    w = tagged S (-1);
    b = {>>{w}};
  end
endmodule
