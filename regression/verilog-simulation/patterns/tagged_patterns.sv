// Tagged patterns (12.6) on packed and unpacked tagged unions (7.3.2) in
// case, if and conditional expressions (12.6.1, 12.6.2, 12.6.3).
module top;
  // the example of 12.6.1
  typedef union tagged {
    struct {
      bit [4:0] reg1, reg2, regd;
    } Add;
    union tagged {
      bit [9:0] JmpU;
      struct {
        bit [1:0] cc;
        bit [9:0] addr;
      } JmpC;
    } Jmp;
  } Instr;
  typedef union tagged { void Invalid; int Valid; } VInt;
  typedef struct packed { bit signed [3:0] hi; bit [3:0] lo; } ps_t;
  // two tag bits, in the most significant bits
  typedef union tagged packed {
    void None;
    ps_t S;
    bit signed [3:0] N;
  } P;
  typedef union tagged packed { P Inner; bit [2:0] Small; } PP;
  typedef union tagged { real R; string Str; byte B; } M;
  typedef struct { int id; VInt v; } rec_t;

  function automatic string dis(Instr i);
    case (i) matches
      tagged Add '{.r1, .r2, .rd} &&& (rd != 0):
        return $sformatf("add r%0d r%0d r%0d", r1, r2, rd);
      tagged Add '{.*, .*, 0}: return "nop";
      tagged Jmp (tagged JmpU .a): return $sformatf("jmp %0d", a);
      tagged Jmp .j:
        case (j) matches
          tagged JmpC '{addr: .a, cc: .c}:
            return $sformatf("jmpc %0d %0d", c, a);
          default: return "wrong";
        endcase
      default: return "none";
    endcase
  endfunction

  function automatic string pk(P p);
    case (p) matches
      tagged S '{-1, .l}: return $sformatf("S -1 %0d", l);
      tagged S .s: return $sformatf("S %0d %0d", s.hi, s.lo);
      tagged N 3: return "N three";
      // signed, and 4 bits wide
      tagged N .n: return $sformatf("N %0d %0d", n, $bits(n));
      tagged None: return "None";
      .*: return "none";
    endcase
  endfunction

  function automatic string mx(M m);
    case (m) matches
      tagged R .r &&& r > 1.0: return $sformatf("R %.2f", r);
      tagged R .*: return "small";
      tagged Str .s: return {"Str ", s};
      tagged B -1: return "B -1";
      tagged B .b: return $sformatf("B %0d", b);
    endcase
    return "none";
  endfunction

  Instr i;
  VInt v, arr[3];
  P p;
  PP pp;
  M m;
  rec_t rec;
  int r;
  int src;
  VInt cv;
  wire [31:0] w = cv matches tagged Valid .n ? n + 1 : 0;

  initial begin
    $display("%s", dis(i));
    i = tagged Add '{1, 2, 3};
    $display("%s", dis(i));
    i = tagged Add '{1, 2, 0};
    $display("%s", dis(i));
    i = tagged Jmp (tagged JmpU 77);
    $display("%s", dis(i));
    i = tagged Jmp (tagged JmpC '{2, 88});
    $display("%s", dis(i));

    p = tagged None;           $display("%s", pk(p));
    p = tagged S '{-1, 12};    $display("%s", pk(p));
    p = tagged S '{-2, 12};    $display("%s", pk(p));
    p = tagged N 3;            $display("%s", pk(p));
    p = tagged N (-5);         $display("%s", pk(p));
    pp = tagged Inner (tagged N (-6));
    if (pp matches tagged Inner (tagged S .*)) $display("wrong");
    else if (pp matches tagged Small .*) $display("wrong");
    else if (pp matches tagged Inner (tagged N .n)) $display("nested %0d", n);

    $display("%s", mx(m));
    m = tagged R 2.5;          $display("%s", mx(m));
    m = tagged R 0.5;          $display("%s", mx(m));
    m = tagged Str "abc";      $display("%s", mx(m));
    m = tagged B (-1);         $display("%s", mx(m));
    m = tagged B 5;            $display("%s", mx(m));

    // no current member
    if (v matches tagged Invalid) $display("wrong");
    else if (v matches tagged Valid .*) $display("wrong");
    else $display("no member");
    v = tagged Invalid;
    r = v matches tagged Valid .n ? n : -1;
    $display("cond %0d", r);
    if (v matches tagged Invalid) $display("invalid");
    v = tagged Valid 42;
    r = v matches tagged Valid .n ? n : -1;
    $display("cond %0d", r);
    // the identifier has the type int of the member
    if (v matches tagged Valid .n &&& n > 40 &&& n - 43 < 0)
      $display("chain %0d", n);
    else $display("wrong");
    if (v matches tagged Valid .n &&& n > 42) $display("wrong");
    else $display("filter");

    // in structures and arrays
    rec = '{7, tagged Valid 9};
    if (rec matches '{.id, tagged Valid .n}) $display("rec %0d %0d", id, n);
    if (rec matches '{v: tagged Invalid, id: .*}) $display("wrong");
    arr[1] = tagged Valid 5;
    arr[2] = tagged Invalid;
    foreach (arr[k])
      case (arr[k]) matches
        tagged Valid .n: $display("arr %0d valid %0d", k, n);
        tagged Invalid: $display("arr %0d invalid", k);
        default: $display("arr %0d none", k);
      endcase

    // a continuous assignment follows the value of the union
    #1 $display("w %0d", w);
    cv = tagged Valid 10;
    #1 $display("w %0d", w);
    cv = tagged Invalid;
    #1 $display("w %0d", w);
  end
endmodule
