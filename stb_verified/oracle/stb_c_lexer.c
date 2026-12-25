// stb_c_lexer.h - v0.12 - public domain Sean Barrett 2013
// lexer for making little C-like languages with recursive-descent parsers
//
// This file provides both the interface and the implementation.
// To instantiate the implementation,
//      #define STB_C_LEXER_IMPLEMENTATION
// in *ONE* source file, before #including this file.
//
// The default configuration is fairly close to a C lexer, although
// suffixes on integer constants are not handled (you can override this).
//
// History:
//     0.12 fix compilation bug for NUL support; better support separate inclusion
//     0.11 fix clang static analysis warning
//     0.10 fix warnings
//     0.09 hex floats, no-stdlib fixes
//     0.08 fix bad pointer comparison
//     0.07 fix mishandling of hexadecimal constants parsed by strtol
//     0.06 fix missing next character after ending quote mark (Andreas Fredriksson)
//     0.05 refixed get_location because github version had lost the fix
//     0.04 fix octal parsing bug
//     0.03 added STB_C_LEX_DISCARD_PREPROCESSOR option
//          refactor API to simplify (only one struct instead of two)
//          change literal enum names to have 'lit' at the end
//     0.02 first public release
//
// Status:
//     - haven't tested compiling as C++
//     - haven't tested the float parsing path
//     - haven't tested the non-default-config paths (e.g. non-stdlib)
//     - only tested default-config paths by eyeballing output of self-parse
//
//     - haven't implemented multiline strings
//     - haven't implemented octal/hex character constants
//     - haven't implemented support for unicode CLEX_char
//     - need to expand error reporting so you don't just get "CLEX_parse_error"
//
// Contributors:
//   Arpad Goretity (bugfix)
//   Alan Hickman (hex floats)
//   github:mundusnine (bugfix)
//
// LICENSE
//
//   See end of file for license information.


#define STB_C_LEX_C_DECIMAL_INTS    Y   //  "0|[1-9][0-9]*"                        CLEX_intlit
#define STB_C_LEX_C_HEX_INTS        Y   //  "0x[0-9a-fA-F]+"                       CLEX_intlit
#define STB_C_LEX_C_OCTAL_INTS      Y   //  "[0-7]+"                               CLEX_intlit
#define STB_C_LEX_C_DECIMAL_FLOATS  Y   //  "[0-9]*(.[0-9]*([eE][-+]?[0-9]+)?)     CLEX_floatlit
#define STB_C_LEX_C99_HEX_FLOATS    N   //  "0x{hex}+(.{hex}*)?[pP][-+]?{hex}+     CLEX_floatlit
#define STB_C_LEX_C_IDENTIFIERS     Y   //  "[_a-zA-Z][_a-zA-Z0-9]*"               CLEX_id
#define STB_C_LEX_C_DQ_STRINGS      Y   //  double-quote-delimited strings with escapes  CLEX_dqstring
#define STB_C_LEX_C_SQ_STRINGS      N   //  single-quote-delimited strings with escapes  CLEX_ssstring
#define STB_C_LEX_C_CHARS           Y   //  single-quote-delimited character with escape CLEX_charlits
#define STB_C_LEX_C_COMMENTS        Y   //  "/* comment */"
#define STB_C_LEX_CPP_COMMENTS      Y   //  "// comment to end of line\n"
#define STB_C_LEX_C_COMPARISONS     Y   //  "==" CLEX_eq  "!=" CLEX_noteq   "<=" CLEX_lesseq  ">=" CLEX_greatereq
#define STB_C_LEX_C_LOGICAL         Y   //  "&&"  CLEX_andand   "||"  CLEX_oror
#define STB_C_LEX_C_SHIFTS          Y   //  "<<"  CLEX_shl      ">>"  CLEX_shr
#define STB_C_LEX_C_INCREMENTS      Y   //  "++"  CLEX_plusplus "--"  CLEX_minusminus
#define STB_C_LEX_C_ARROW           Y   //  "->"  CLEX_arrow
#define STB_C_LEX_EQUAL_ARROW       N   //  "=>"  CLEX_eqarrow
#define STB_C_LEX_C_BITWISEEQ       Y   //  "&="  CLEX_andeq    "|="  CLEX_oreq     "^="  CLEX_xoreq
#define STB_C_LEX_C_ARITHEQ         Y   //  "+="  CLEX_pluseq   "-="  CLEX_minuseq
                                        //  "*="  CLEX_muleq    "/="  CLEX_diveq    "%=" CLEX_modeq
                                        //  if both STB_C_LEX_SHIFTS & STB_C_LEX_ARITHEQ:
                                        //                      "<<=" CLEX_shleq    ">>=" CLEX_shreq

#define STB_C_LEX_PARSE_SUFFIXES    N   // letters after numbers are parsed as part of those numbers, and must be in suffix list below
#define STB_C_LEX_DECIMAL_SUFFIXES  ""  // decimal integer suffixes e.g. "uUlL" -- these are returned as-is in string storage
#define STB_C_LEX_HEX_SUFFIXES      ""  // e.g. "uUlL"
#define STB_C_LEX_OCTAL_SUFFIXES    ""  // e.g. "uUlL"
#define STB_C_LEX_FLOAT_SUFFIXES    ""  //

#define STB_C_LEX_0_IS_EOF             N  // if Y, ends parsing at '\0'; if N, returns '\0' as token
#define STB_C_LEX_INTEGERS_AS_DOUBLES  N  // parses integers as doubles so they can be larger than 'int', but only if STB_C_LEX_STDLIB==N
#define STB_C_LEX_MULTILINE_DSTRINGS   N  // allow newlines in double-quoted strings
#define STB_C_LEX_MULTILINE_SSTRINGS   N  // allow newlines in single-quoted strings
#define STB_C_LEX_USE_STDLIB           Y  // use strtod,strtol for parsing #s; otherwise inaccurate hack
#define STB_C_LEX_DOLLAR_IDENTIFIER    Y  // allow $ as an identifier character
#define STB_C_LEX_FLOAT_NO_DECIMAL     Y  // allow floats that have no decimal point if they have an exponent

#define STB_C_LEX_DEFINE_ALL_TOKEN_NAMES  N   // if Y, all CLEX_ token names are defined, even if never returned
                                              // leaving it as N should help you catch config bugs

#define STB_C_LEX_DISCARD_PREPROCESSOR    Y   // discard C-preprocessor directives (e.g. after prepocess
                                              // still have #line, #pragma, etc)

struct stb_lexer
{
   // lexer variables
   char *input_stream;
   char *eof;
   char *parse_point;
   char *string_storage;
   int   string_storage_len;

   // lexer parse location for error messages
   char *where_firstchar;
   char *where_lastchar;

   // lexer token variables
   long token;
   double real_number;
   long   int_number;
   char *string;
   int string_len;
};
typedef struct stb_lexer stb_lexer;


typedef struct stb_lex_location
{
   int line_number;
   int line_offset;
};
typedef struct stb_lex_location stb_lex_location;


enum
{
   CLEX_eof = 256,
   CLEX_parse_error,
   CLEX_intlit        ,
   CLEX_floatlit      ,
   CLEX_id            ,
   CLEX_dqstring      ,
   CLEX_sqstring      ,
   CLEX_charlit       ,
   CLEX_eq            ,
   CLEX_noteq         ,
   CLEX_lesseq        ,
   CLEX_greatereq     ,
   CLEX_andand        ,
   CLEX_oror          ,
   CLEX_shl           ,
   CLEX_shr           ,
   CLEX_plusplus      ,
   CLEX_minusminus    ,
   CLEX_pluseq        ,
   CLEX_minuseq       ,
   CLEX_muleq         ,
   CLEX_diveq         ,
   CLEX_modeq         ,
   CLEX_andeq         ,
   CLEX_oreq          ,
   CLEX_xoreq         ,
   CLEX_arrow         ,
   CLEX_eqarrow       ,
   CLEX_shleq, CLEX_shreq,

   CLEX_first_unused_token

};


// Hacky definitions so we can easily #if on them
#define Y(x) 1
#define N(x) 0


#include <stdlib.h>
#include <string.h>


// API function
/*@
    requires \valid(lexer);
    requires \valid(input_stream);
    requires \valid(input_stream_end);
    requires \valid(string_store);
    requires \separated(lexer, input_stream, input_stream_end, string_store);

    ensures lexer->input_stream == (char *) input_stream;
    ensures lexer->eof == (char *) input_stream_end;
    ensures lexer->parse_point == (char *) input_stream;
    ensures lexer->string_storage == string_store;
    ensures lexer->string_storage_len == store_length;

    assigns lexer->input_stream, lexer->eof, lexer->parse_point, lexer->string_storage, lexer->string_storage_len; 
*/
void stb_c_lexer_init(stb_lexer *lexer, const char *input_stream, const char *input_stream_end, char *string_store, int store_length)
{
    lexer->input_stream = (char *) input_stream;
    lexer->eof = (char *) input_stream_end;
    lexer->parse_point = (char *) input_stream;
    lexer->string_storage = string_store;
    lexer->string_storage_len = store_length;
}


// main helper function for returning a parsed token
/*@
    requires \valid(lexer);
    requires \valid(start);
    requires \valid(end);
    requires \separated(lexer, start, end);

    ensures lexer->token == token;
    ensures lexer->where_firstchar == start;
    ensures lexer->where_lastchar == end;
    ensures lexer->parse_point == end+1;
    ensures \result == 1;

    assigns lexer->token, lexer->where_firstchar, lexer->where_lastchar, lexer->parse_point; 
*/
static int stb__clex_token(stb_lexer *lexer, int token, char *start, char *end)
{
    lexer->token = token;
    lexer->where_firstchar = start;
    lexer->where_lastchar = end;
    lexer->parse_point = end+1;
    return 1;
}


// helper function for returning eof
/*@
    requires \valid(lexer);
    ensures lexer->token == CLEX_eof;
    ensures \result == 0;
    assigns lexer->token;
*/
static int stb__clex_eof(stb_lexer *lexer)
{
    lexer->token = CLEX_eof;
    return 0;
}


/*@
    ensures \result <==> (x == ' ' || x == '\t' || x == '\r' || x == '\n' || x == '\f');
    assigns \nothing;
*/
static int stb__clex_iswhite(int x)
{
    return x == ' ' || x == '\t' || x == '\r' || x == '\n' || x == '\f';
}


/*@
    requires \valid(str + (0..strlen(str)));
    requires length == strlen(str);
    requires length >= 0;
    ensures (\exists int k; 0 <= k && k < length && str[k] == ch) ==> *\result == ch;
    ensures (\exists int k; 0 <= k && k < length && str[k] == ch) ==> (\forall int k; (0 <= k && k < (int)(\result-str)) ==> str[k] != ch);
    ensures !(\exists int k; 0 <= k && k < length && str[k] == ch) ==> \result == 0;
    assigns \nothing;
*/
static const char *stb__strchr(const int length, const char *str, int ch)
{
    /*@
        loop invariant \valid(str + (0..strlen(str)));
        loop invariant 0 <= i && i <= length;
        loop invariant \forall int k; (0 <= k && k < i) ==> (str[k] != ch);
        loop assigns i;
        loop variant strlen(str) - i;
    */
    for (int i = 0; i < length; ++i)
        if (str[i] == ch)
            return &(str[i]);
    return 0;
}


/*@
    requires \valid_read(p);
    requires *p == '\\' ==> \valid_read(p+1);
    requires \valid(q); 

    ensures (*p == '\\' && p[1] == '\\') ==> (*q == p+2 && \result == '\\');
    ensures (*p == '\\' && p[1] == '\'') ==> (*q == p+2 && \result == '\'');
    ensures (*p == '\\' && p[1] == '"') ==> (*q == p+2 && \result == '"');
    ensures (*p == '\\' && p[1] == 't') ==> (*q == p+2 && \result == '\t');
    ensures (*p == '\\' && p[1] == 'f') ==> (*q == p+2 && \result == '\f');
    ensures (*p == '\\' && p[1] == 'n') ==> (*q == p+2 && \result == '\n');
    ensures (*p == '\\' && p[1] == 'r') ==> (*q == p+2 && \result == '\r');
    ensures (*p == '\\' && p[1] == '0') ==> (*q == p+2 && \result == '\0');
    ensures (*p == '\\' && p[1] == 'x') ==> (*q == p+2 && \result == -1);
    ensures (*p == '\\' && p[1] == 'X') ==> (*q == p+2 && \result == -1);
    ensures (*p == '\\' && p[1] == 'u') ==> (*q == p+2 && \result == -1);
    ensures (*p == '\\' && p[1] == '\'' && p[1] != '\\' && p[1] == '"' && p[1] != 't' && p[1] != 'f' && p[1] != 'n' && p[1] != 'r' && p[1] != '0' && p[1] != 'x' && p[1] != 'X' && p[1] != 'u') ==> (*q == p+1 && \result == *p);
    ensures (*p != '\\') ==> (*q == p+1 && \result == (unsigned char)*p);
    
    assigns *q;
*/
static int stb__clex_parse_char(char *p, char **q)
{
    if (*p == '\\') {
        *q = p+2; // tentatively guess we'll parse two characters
        switch(p[1]) {
            case '\\': return '\\';
            case '\'': return '\'';
            case '"': return '"';
            case 't': return '\t';
            case 'f': return '\f';
            case 'n': return '\n';
            case 'r': return '\r';
            case '0': return '\0'; // @TODO ocatal constants
            case 'x': case 'X': return -1; // @TODO hex constants
            case 'u': return -1; // @TODO unicode constants
        }
    }
    *q = p+1;
    return (unsigned char) *p;
}