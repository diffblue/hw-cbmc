// Statements allowed in always_comb, always_latch, always_ff and final
// procedures (9.2.2.2.2, 9.2.2.4, 9.2.3) and jump statements (12.8);
// accepted by slang, apart from the cases marked (*)
module procedure_restrictions(input logic clk, rst, en, d, output logic q, r, s);
  logic a, b, c, l, x0, x1, x2, x3;
  event e;
  int k;
  int arr[3];
  task automatic plain;      // does not block
    k = k + 1;
  endtask
  task automatic spawns;     // (*) blocks only in a fork-join_none
    fork
      #1 k = 0;
    join_none
  endtask
  function automatic void nb_trigger;
    ->> #1 e;                // (*) a nonblocking trigger does not block (13.4.4)
  endfunction
  // always_comb: delays of nonblocking assignments, event triggers, tasks
  // that do not block, immediate and concurrent assertions
  always_comb begin
    a <= #1 b;
    ->e;
    plain();
    spawns();
    assert (a == a);
    assert property (@(posedge clk) a);
    b = c;
  end
  always_latch if (en) l <= d;
  // always_ff: the single event control can be anywhere in its text
  always_ff @(posedge clk or posedge rst) if (rst) q <= 0; else q <= d;
  always_ff begin
    x0 <= 0;
    @(posedge clk) x0 <= 1;
  end
  always_ff if (en) @(posedge clk) x1 <= d;
  always_ff @(posedge clk) begin
    x2 <= #1 d;
    x3 <= @(posedge clk) d;
    r <= repeat (2) @(posedge clk) d;
    wait (en) s <= d;
    fork
      plain();
    join
    fork
      $display("x");
    join_none
  end
  // final: the statements of a function
  final begin
    q <= 1;
    ->e;
    nb_trigger();
    disable fork;
    fork
      $display("q");
    join_none
  end
  // jump statements
  task automatic jumps;
    for (int i = 0; i < 3; i++) begin
      case (i)
        0: continue;
        default: break;
      endcase
    end
    forever begin
      if (k > 3) break; else continue;
    end
    fork
      forever begin
        break;
      end
    join
    forever begin
      fork
        begin end
      join_none
      break;
    end
    foreach (arr[i]) if (arr[i] == 0) break;
    do break; while (1);
    while (1) continue;
    repeat (2) break;
    return;
  endtask
  function automatic int f;
    for (int i = 0; i < 3; i++) break;
    return 1;
  endfunction
  initial begin
    randsequence (main)
      main : { if (en) break; } other;
      other : { return; };
    endsequence
    forever begin
      randsequence (top)
        top : { break; };
      endsequence
      break;
    end
    fork
      randsequence (one)
        one : { return; };
      endsequence
    join
  end
endmodule
