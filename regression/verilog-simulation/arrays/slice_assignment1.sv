// Slices of unpacked arrays as targets of assignments
// (IEEE 1800-2017 7.4.3, 7.4.5, 7.6).

module top;
  typedef struct { int d[7:0]; int e; } s_t;

  int a[7:0], b[7:0];   // descending
  int c[0:7];           // ascending
  int m[0:1][7:0];
  s_t s;
  int i, dyn[];
  logic [7:0] n[3:0];

  // a constant function (13.4.3)
  function automatic int f();
    int x[0:3], y[1:0];
    int p = 3;
    x = '{1, 2, 3, 4};
    y = '{8, 9};
    x[1:2] = y;         // 1 8 9 4
    x[0:1] = x[1:2];    // 8 9 9 4
    x[p+:2] = y;        // 8 9 9 8
    return x[0] * 1000 + x[1] * 100 + x[2] * 10 + x[3];
  endfunction

  localparam int F = f();

  task automatic by_output(output int x[0:2]);
    x = '{31, 32, 33};
  endtask

  initial begin
    foreach (a[j]) begin a[j] = j; b[j] = 10 + j; c[j] = 20 + j; end
    m[0] = b; m[1] = b; s.d = b;

    // elements correspond from left to right (7.6)
    b[5:3] = a[2:0];             $display("const:      %p", b);
    b[5:3] = '{7, 8, 9};         $display("pattern:    %p", b);
    b[4+:3] = a[1+:3];           $display("plus:       %p", b);
    b[4-:3] = a[7-:3];           $display("minus:      %p", b);
    c[2:4] = a[7:5];             $display("ascending:  %p", c);
    c[5+:2] = a[1:0];            $display("asc. plus:  %p", c);
    c[1-:2] = a[1:0];            $display("asc. minus: %p", c);

    // the source is read before the target is written
    b = a; b[5:3] = b[4:2];      $display("overlap 1:  %p", b);
    b = a; b[4:2] = b[5:3];      $display("overlap 2:  %p", b);

    // outer indices and members
    m[1][2:0] = a[5:3];          $display("index:      %p", m[1]);
    m[0:1] = '{a, b};            $display("rows:       %p", m);
    s.d[2:0] = a[5:3];           $display("member:     %p", s);

    // nonblocking: the position is evaluated now, the update is later
    b = a; i = 5;
    b[i+:3] <= a[2:0];
    i = 0;                       $display("before NBA: %p", b);
    #1                           $display("after NBA:  %p", b);

    // elements that are out of range are not written and read as x or 0
    b = a; i = 6;
    b[i+:4] = '{1, 2, 3, 4};     $display("high:       %p", b);
    i = -1;
    b[i+:2] = '{5, 6};           $display("low:        %p", b);
    i = 20;
    b[i+:2] = '{5, 6};           $display("outside:    %p", b);
    n = '{4, 3, 2, 1}; i = 3;    $display("read:       %p %p", n[i+:2], b[i+4+:2]);

    // an index with x: no write
    begin
      integer k;
      n[k+:2] = '{7, 7};         $display("x index:    %p %p", n, n[k+:2]);
    end

    by_output(b[4:2]);           $display("output:     %p", b);

    // dynamic arrays
    dyn = '{1, 2, 3, 4};
    dyn[1:2] = a[7:6];           $display("dynamic:    %p", dyn);

    $display("constant:   %0d", F);
  end
endmodule
