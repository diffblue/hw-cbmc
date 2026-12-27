// Deferred immediate assertions (16.4): `assert #0` reports mature in
// the Observed region and their actions run in the Reactive region,
// `assert final` reports mature in the Postponed region; a process that
// resumes after an event control flushes its pending reports (16.4.2).
module m;
  logic a = 0, b = 0, d = 0;
  int c = 0;
  logic not_d;
  // 16.4.2: the continuous assignment settles before the reports mature
  assign not_d = !d;
  always_comb begin : b1
    d1: assert #0 (not_d != d) else $display("t=%0t d1 failed", $time);
  end
  // the arguments are evaluated when the assertion is executed
  always @(a or b) begin : p
    a0: assert #0 (a == b) else $display("t=%0t a0 failed: a=%0d b=%0d c=%0d", $time, a, b, c);
    ai: assert (a == b) else $display("t=%0t ai failed: a=%0d b=%0d", $time, a, b);
  end
  // `#0` actions run in the Reactive region: `fix` makes the process run
  // again, which flushes the pending report of the final assertion
  logic x = 0, y = 0;
  task fix(input logic v);
    $display("t=%0t fix(%0d)", $time, v);
    y = v;
  endtask
  always @(x or y) begin : q
    f1: assert final (x == y) else $display("t=%0t f1 failed", $time);
    o1: assert #0 (x == y) else fix(x);
  end
  // a final assertion that fails is reported in the Postponed region,
  // with the value it had when the assertion was executed
  logic [3:0] u = 0;
  always @(u) begin : r
    f2: assert final (u != 4'd5) else $display("t=%0t f2 failed: u=%0d", $time, u);
    f3: assert final (u != 4'd5) $display("t=%0t f3 passed: u=%0d", $time, u);
  end
  // deferred cover: only the pass statement
  always @(u) begin : cv
    c1: cover #0 (u == 4'd7) $display("t=%0t c1 covered", $time);
  end
  // disabling the outermost block of a procedure flushes its queue (16.4.4)
  logic e = 0, clr = 0;
  always @(e) begin : b2
    a2: assert #0 (!e) else $display("t=%0t a2 failed", $time);
  end
  always @(clr) begin : b3
    disable b2;
  end
  // the report queues are per process (16.4.5): the flush of the first
  // process does not cancel the report of the second one
  function automatic bit chk(int v, int w);
    a5: assert #0 (v == w) else $display("t=%0t a5 failed: v=%0d w=%0d", $time, v, w);
    return v == w;
  endfunction
  int p1 = 0, q1 = 0, p2 = 0, q2 = 0;
  bit r1, r2;
  always_comb r1 = chk(p1, q1);
  always_comb r2 = chk(p2, q2);
  // a static deferred assertion (16.4.3) with the default message
  logic g = 0, h = 0;
  st: assert #0 (g == h);
  initial begin
    #1 a = 1; #0 b = 1;              // glitch: no report of a0
    #1 c = 1; a = 0; #0 c = 2;       // reported, with c = 1
    #1 d = 1;
    #1 x = 1;                        // fix(1), no report of f1
    #1 u = 5; #0 u = 6; #0 u = 5;    // one report of f2
    #1 u = 7; #0 u = 8; #0 u = 7;    // c1 covered once
    #1 e = 1; #0 clr = 1;            // a2 not reported
    #1 p1 = 1; p2 = 1; #0 q1 = 1;    // a5 reported once
    #1 g = 1; #0 h = 1;              // no report
    #1 h = 0;                        // reported
    #1 $display("t=%0t done", $time);
  end
endmodule
