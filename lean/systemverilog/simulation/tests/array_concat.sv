// Unpacked array concatenation (10.10), queue slices (7.10.1) and
// streaming concatenation (11.4.14).
module top;
  int s[] = {10, 20, 2, 11, 5};
  int q[$];
  int a3[1:3];
  byte ba[2];
  string sa[2];
  string hello = "hello";
  int j;
  byte bq[$];
  bit [95:0] y;
  int aa[int];
  initial begin
    q = {1, 2, 3};
    q = {q[0:1], 10, q[2:$]};
    $display("%p", q);
    q = {};
    $display("%0d", q.size());
    a3 = {1, 2, 3};
    ba = {4'h6, 4'hf};
    sa = {hello, " world"};
    $display("%p %p %s%s", a3, ba, sa[0], sa[1]);
    aa[3] = 30; aa[-2] = 20;
    q = {q, s, aa};
    $display("%p %0d %0d", q, q.size, q[$]);
    j = {<< byte {32'h01020304}};
    bq = {<< byte {j}};
    $display("%h %p", j, bq);
    y = {>> {j, j, j}};
    $display("%h", y);
    {>> {j}} = 32'hdeadbeef;
    $display("%h", j);
    y = {<< 4 {j}};
    $display("%h", y);
  end
endmodule
