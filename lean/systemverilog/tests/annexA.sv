// Constructs of the formal syntax (Annex A) found by differential fuzzing
// against EBMC.

module sub #(parameter P = 1, parameter type T = logic) (input logic a, input logic b);
endmodule

// non-ANSI ports with port expressions and empty ports (23.2.2.1, A.1.3)
module renamed(.c(d), {e, f}, , g[1:0], .h());
  input d;
  input e, f;
  input [3:0] g;
endmodule

module trailing(a, );
  input a;
endmodule

(* top = 1, keep *)
module annexA;
  logic a, b, c, d, z, z2, z3, da, dc, dd;
  logic [7:0] w1, x, y;
  int i, j, k;
  event ev;

  // delay3 / delay2: up to three mintypmax values (A.2.2.3, B03, L03, L04)
  assign #(1, 2) da = b;
  assign #(1:2:3, 4, 5) dc = b;
  assign #1.5 dd = b;
  wire #(1, 2:3:4) w2 = b;
  // `1step` is a time literal (A.8.4, B02)
  wire #1step w3 = b;
  wire #10ns w4 = b;

  // an attribute instance after a binary or unary operator and on items
  (* full_case *) assign w1 = x + (* foo *) y;
  assign z3 = & (* bar = 2 *) x;
  assign z2 = c ? (* sel *) a : b;

  // `[+` is a repetition only in `[+]` (B04)
  localparam int LI = 3;
  wire [3:0] w5 = w1[+ LI : 0];
  wire w6 = w1[+i];

  // the operand of a unary operator is a primary (A.8.3)
  wire [7:0] w7 = -(-x);
  wire [7:0] w8 = -8'd5 + ~(x) + &x[3:0] + !x[0] + -'1;

  // a type in a named parameter connection, and a cast (L07)
  sub #(.P(logic'(1)), .T(byte)) u1 (.a, .b);
  sub #(.P(1:2:3)) u2 (a, b);
  sub #() u3 ((* conn *) a, );
  sub u4 ((* conn *) .a(a), .b());

  renamed r1 (a, {c, d}, , x[1:0], z);
  trailing t1 (a, );

  // a generate `if` without `begin` has exactly one item (L02)
  if (1) localparam lp = 1;
  byte bt;

  function automatic int f(int p = 1, int q = 2);
    return p + q;
  endfunction

  task t(input int n);
  endtask

  // tf_item_declarations without a port list (13.3, L10)
  function int g;
    input int n;
    g = n;
  endfunction

  initial begin
    // timing controls: `@ name` / `# delay_value` take no parentheses (L01)
    z = @ev (a) & b;
    z = #k (a) + b;
    #(1:2:3) a = 1;
    // intra-assignment `repeat (n) @ev` (L05)
    a = repeat (2) @(posedge c) b;
    a <= repeat (2) @(posedge c) b;
    a <= @(c) b;
    // procedural continuous assignments (L06)
    assign a = b;
    deassign a;
    force w2 = c;
    force a = b;
    release w2;
    release a;
    // omitted arguments (13.5.3, L14)
    i = f(, 3);
    i = f(2, );
    i = f( , );
    $display(a, , b);
    // for-step assignments (L11)
    for (i = 0; i < 2; i++, j += 2, k = k + 1) ;
    for (i = 0; i < 2; ++i, f()) ;
    // attribute instances on statements and declarations
    (* stmt *) a = 1;
    (* null_stmt *) ;
    begin
      (* blk *) int q;
      q = 1;
    end
    i (* incr *) ++;
    @(*) a = b;
    @( * ) a = b;
    @(* ) a = b;
  end

  always @(*) begin end
  always @( *) begin end

  // assignment patterns: positional, keyed, type keys, replication (A.6.7.1, B01)
  typedef struct packed { int m; byte n; } s_t;
  s_t s1, s2, s3;
  int arr [3];
  initial begin
    s1 = '{1, 2};
    s2 = '{m: 1, n: 2};
    s3 = '{int: 1, default: 0};
    s3 = '{byte: 1, int: 2};
    arr = '{3{5}};
    arr = '{0: 1, default: 2};
  end

  // generate `for` with the forms of genvar_iteration
  for (genvar gi = 0; gi < 2; gi++) begin : l1 end
  for (genvar gi = 0; gi < 2; ++gi) begin : l2 end
  for (genvar gi = 0; gi < 4; gi += 2) begin : l3 end
endmodule

// attribute instances on ports, members, subroutine ports, class and
// modport items (A.1.3, A.2.2.1, A.2.7, A.1.9, A.2.9)
module attr_ports ((* p *) input logic a, (* q *) output logic b);
  typedef struct packed { (* m *) logic x; } st_t;
  function automatic logic f((* fp *) input logic i, (* fq *) logic j);
    return i & j;
  endfunction
  assign b = f (* call *) (a, a);
  sequence s1; a ##1 b; endsequence
  localparam int n = 2;
  assert property (@(posedge a) a ##n b);
endmodule

interface attr_if;
  logic r;
  modport mp ((* dir *) input r);
endinterface

class attr_c;
  (* prop *) int x;
  (* meth *) function void m(); endfunction
endclass
