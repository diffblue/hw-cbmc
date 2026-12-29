-- IEEE 1076-1987 13.10: a string literal delimited by % must not
-- contain a quotation mark
entity percent_string_quote87 is
end;
architecture rtl of percent_string_quote87 is
  constant s : string(1 to 3) := %a"b%;
begin
end;
