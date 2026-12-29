// built-in DPI imports of the UVM library (35.5): regular expressions
module top;
  import "DPI-C" context function int uvm_re_match(string re, string str);
  import "DPI-C" context function string uvm_glob_to_re(string glob);
  import "DPI-C" function chandle uvm_dpi_regcomp(string regex);
  import "DPI-C" function int uvm_dpi_regexec(chandle preg, string str);
  import "DPI-C" function void uvm_dpi_regfree(chandle preg);
  // an SV name different from the C name
  import "DPI-C" uvm_re_match = function int rematch(string re, string str);

  int errs = 0;
  // 1: the expression must match, 0: it must not
  task chk(string re, string s, bit exp);
    bit got;
    got = (uvm_re_match(re, s) == 0);
    if (got != exp) begin
      errs++;
      $display("FAIL re=%s str=%s got=%0d", re, s, got);
    end
  endtask

  chandle h;
  initial begin
    // unanchored search, literals
    chk("abc", "xxabcxx", 1);
    chk("abc", "xxabxcxx", 0);
    chk("", "anything", 1);
    // anchors
    chk("^abc", "abcd", 1);
    chk("^abc", "xabc", 0);
    chk("abc$", "xabc", 1);
    chk("abc$", "abcx", 0);
    chk("^$", "", 1);
    chk("^$", "a", 0);
    // . * + ?
    chk("^a.c$", "abc", 1);
    chk("^a.c$", "ac", 0);
    chk("^ab*c$", "ac", 1);
    chk("^ab*c$", "abbbc", 1);
    chk("^ab+c$", "ac", 0);
    chk("^ab+c$", "abbc", 1);
    chk("^ab?c$", "abbc", 0);
    chk("^ab?c$", "ac", 1);
    // alternation and groups
    chk("^(foo|bar)baz$", "barbaz", 1);
    chk("^(foo|bar)baz$", "foobaz", 1);
    chk("^(foo|bar)baz$", "bazbaz", 0);
    chk("^(ab)+$", "ababab", 1);
    chk("^(ab)+$", "aba", 0);
    chk("^(a*)*$", "aaaa", 1);
    chk("^(a|b)*c$", "abbac", 1);
    chk("a|b", "xbx", 1);
    // brackets
    chk("^[abc]+$", "abcabc", 1);
    chk("^[abc]+$", "abcd", 0);
    chk("^[a-c]+$", "abcb", 1);
    chk("^[^a-c]+$", "xyz", 1);
    chk("^[^a-c]+$", "xaz", 0);
    chk("^[]a]+$", "a]a", 1);
    chk("^[a-]+$", "a-a", 1);
    chk("^[[:digit:]]+$", "12345", 1);
    chk("^[[:digit:]]+$", "12a45", 0);
    chk("^[[:alpha:]_][[:alnum:]_]*$", "uvm_test_top", 1);
    // escapes
    chk("^a\\.b$", "a.b", 1);
    chk("^a\\.b$", "axb", 0);
    chk("^\\(x\\)$", "(x)", 1);
    chk("^\\w+$", "ab_9", 1);
    chk("^\\w+$", "ab-9", 0);
    // intervals
    chk("^a{3}$", "aaa", 1);
    chk("^a{3}$", "aa", 0);
    chk("^a{2,}$", "aaaa", 1);
    chk("^a{2,3}$", "aaaa", 0);
    chk("^a{2,3}$", "aa", 1);
    // delimiting slashes are removed
    chk("/^a.c$/", "abc", 1);
    chk("/^a.c$/", "abcd", 0);
    // errors: unmatched ( and leading *, unterminated bracket
    chk("(a", "a", 0);
    chk("*a", "a", 0);
    chk("[a", "a", 0);
    if (uvm_re_match("(a", "a") == 0) errs++;
    // the SV name of an import with a C name
    if (rematch("^x+$", "xxx") != 0) errs++;

    // glob to regular expression (uvm_regex.cc)
    $display("%s", uvm_glob_to_re("*"));
    $display("%s", uvm_glob_to_re("a.b"));
    $display("%s", uvm_glob_to_re("env.*.drv?"));
    $display("%s", uvm_glob_to_re("^a+b$"));
    $display("%s", uvm_glob_to_re("[x](y)"));
    $display("%s", uvm_glob_to_re(""));
    $display("%s", uvm_glob_to_re("/"));
    $display("%s", uvm_glob_to_re("/a.*/"));
    chk(uvm_glob_to_re("uvm_test_top.env.*"), "uvm_test_top.env.agent", 1);
    chk(uvm_glob_to_re("uvm_test_top.env.*"), "uvm_test_top_env_agent", 0);
    chk(uvm_glob_to_re("a?c"), "abc", 1);
    chk(uvm_glob_to_re("a?c"), "abcd", 0);

    // chandles
    h = uvm_dpi_regcomp("^h[ae]llo$");
    if (h == null) begin errs++; $display("FAIL regcomp"); end
    if (uvm_dpi_regexec(h, "hello") != 0) begin errs++; $display("FAIL regexec 1"); end
    if (uvm_dpi_regexec(h, "hullo") == 0) begin errs++; $display("FAIL regexec 2"); end
    uvm_dpi_regfree(h);
    if (uvm_dpi_regexec(h, "hello") == 0) begin errs++; $display("FAIL regexec after free"); end
    h = uvm_dpi_regcomp("(");
    if (h != null) begin errs++; $display("FAIL bad regcomp"); end
    if (uvm_dpi_regexec(null, "x") == 0) begin errs++; $display("FAIL regexec null"); end
    uvm_dpi_regfree(null);
    $display("errors: %0d", errs);
  end
endmodule
