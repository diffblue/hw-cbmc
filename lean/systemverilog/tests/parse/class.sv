// --show-parse of classes (8), class items and constraints (18.5);
// checked by tests/run.sh against class.expected
virtual class base #(int W = 4, type T = bit);
  static local int count;   // 8.9, 8.18
  protected rand bit [W-1:0] r;
  randc bit [1:0] rc;       // 18.4.2
  pure virtual function int get();  // 8.21
  virtual task show(input int x);
    $display(x);
  endtask
endclass

class derived extends base #(8, logic);
  rand int x, y, z;
  rand int arr[4];
  function new(int v);
    x = v;
  endfunction
  virtual function int get();
    return x;
  endfunction
  // 18.5.4 dist, 18.5.5 uniqueness, 18.5.6 implication, 18.5.7 if-else,
  // 18.5.8.1 foreach, 18.5.9 solve-before, 18.5.13 soft, 18.5.14.2
  // disable soft
  constraint c1 {
    x dist {0 := 1, [1:3] :/ 2, 4};
    soft y > 2;
    unique {x, y};
    x > 0 -> y < 10;
    if (x == 1) z == 2; else { z == 3; z != 4; }
    if (y == 0) z == 0;
    foreach (arr[i]) arr[i] < i + 1;
    disable soft y;
    solve x before y, z;
    z dist {[0:1] := 1, default :/ 2};  // 18.5.4 (default, new in 2023)
  }
  static constraint c2 { soft z dist {[0:9] := 1}; }
  class inner;
    int q;
  endclass
endclass

module top;
  derived d;
  initial begin
    d = new(5);
    // 18.7 in-line constraints: printed from their encoding
    void'(d.randomize() with { x dist {1 := 2, [3:4] :/ 1};
                               soft y == 1;
                               unique {x, z};
                               x == 1 -> y == 2;
                               if (z > 0) x < 5; else x > 6;
                               if (z == 0) y != 0;
                               foreach (arr[j]) arr[j] > 0;
                               disable soft y;
                               solve x before y;
                               z dist {default :/ 1, 5}; });
    void'(d.randomize() with (x) { x < 3; });
  end
endmodule
