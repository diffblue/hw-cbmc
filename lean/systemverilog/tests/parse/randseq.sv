// --show-parse of randcase (18.16) and randsequence (18.17); checked by
// tests/run.sh against randseq.expected
function int F();
  int x;
  randsequence( main )
    // 18.17.1 weights, 18.17.5 rand join, 18.17 code blocks
    main : first second | first := 2 { x = 1; } | rand join (0.5) first second
         | rand join first third;
    first : add | { x = x + 20; } := (x + 1);
    second : { if (x == 1) return; x = x + 10; };
    // 18.17.2 if-else, 18.17.4 repeat, 18.17.3 case
    third : if (x > 3) first else second | if (x < 0) first
          | repeat (2) first | case (x) 1, 2: first; 3: second; default second; endcase;
    // a production without arguments (production arguments, 18.17.7, are
    // not printed by --show-parse)
    void add : { x = x + 1; };
  endsequence
  return x;
endfunction

function int G();
  // 18.17.8 production values; no start production
  randsequence()
    int top : val { return val + 1; };
    int val : { return 41; };
  endsequence
  return 0;
endfunction

module top;
  int x, a;
  initial begin
    x = F();
    randcase
      3 : a = 1;
      x + 1 : a = 3;
    endcase
  end
endmodule
