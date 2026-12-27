// a string literal assigned to an unpacked array of bytes is left
// justified (5.9); replication in a structure pattern (10.9.2)
module top;
  byte b [3:0] = "hi2";
  byte c [0:1] = "hello";
  byte q [$];
  struct {int X, Y, Z;} xyz = '{3{7}};
  initial begin
    q = "abc";
    $display("%h %h %h %h", b[3], b[2], b[1], b[0]);
    $display("%h %h", c[0], c[1]);
    $display("%0d %h", q.size(), q[2]);
    $display("%0d %0d %0d", xyz.X, xyz.Y, xyz.Z);
  end
endmodule
