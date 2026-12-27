// $monitor, net delays, always_latch, associative and unpacked arrays,
// unpacked structures, x semantics, operators.
module tb;
  logic [3:0] a = 0, b;
  logic en, d, q;
  int aa [string];
  int arr1 [3], arr2 [3];
  typedef struct { int x; logic [7:0] y; } rec_t;
  rec_t r;
  wire #2 w = a[0];
  real re;
  integer k;
  always_latch if (en) q = d;
  initial begin
    $monitor("mon t=%0t a=%0d w=%b", $time, a, w);
    #1 a = 1;
    #5 a = 2;
    #5 a = 3;
    en = 1; d = 1;
    #1 $display("latch q=%b", q);
    en = 0; d = 0;
    #1 $display("latch q=%b", q);
    aa["one"] = 1; aa["two"] = 2;
    $display("aa: %0d %0d size=%0d exists=%0d", aa["one"], aa["two"], aa.size(), aa.exists("three"));
    arr1 = '{1, 2, 3};
    arr2 = arr1;
    arr2[1] = 20;
    $display("arr1 %0d %0d %0d arr2 %0d %0d %0d", arr1[0], arr1[1], arr1[2], arr2[0], arr2[1], arr2[2]);
    r.x = 5; r.y = 8'hff;
    $display("r.x=%0d r.y=%0d", r.x, r.y);
    b = 4'bx;
    if (b) $display("bad"); else $display("x is false in if");
    $display("inside: %b %b", 4'd3 inside {1, [2:4]}, 4'd7 inside {1, [2:4]});
    re = 1.5 * 3;
    k = re;
    $display("re=%0.2f k=%0d", re, k);
    $display("rand %0d %0d", $urandom_range(10, 1) <= 10, $random(k) != 0);
    $display("$bits=%0d $size=%0d", $bits(rec_t), $size(arr1));
    $display("cond x: %b", b[0] ? 4'b1010 : 4'b1000);
    $display("pow %0d %0d", 2 ** 10, (-2) ** 3);
    $display("shift %b %b", 8'b1001_0110 << 2, 8'sb1001_0110 >>> 2);
    $display("cmp %b %b %b", 4'b1x00 == 4'b1x00, 4'b1x00 === 4'b1x00, 4'b1100 ==? 4'b1x0z);
    $display("red %b %b %b", &4'b1111, |4'b0000, ^4'b1011);
    $display("concat %h repl %b", {4'ha, 4'hb}, {3{2'b10}});
  end
endmodule
